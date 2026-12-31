(* SBC7_16382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16382_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD1RG_1RD1RE_1LF0RB_1LD0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16382_01 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LA_1RE1LE_1LC0LF_0RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16382_02 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LA_1RE1LE_1LC0LG_0RB---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16382_03 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LA_1RE1LE_1LC0LG_0RB---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16382_04 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LA_1RE1LE_1LC0LG_0RB---_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_16382_05 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LG_1RE1RG_1LF0LA_0LA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16382_06 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RA_1LB1RF_1LC---_0LG1LC_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LA_1RB1LF_1RC---_0RG1RC_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16382_07 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RA_1LB1RF_1LC---_0LG1LC_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LA_1RB1LF_1RC---_0RG1RC_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_16382_08 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA---_0LG0RF_0LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_16382_09 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA---_0LG0RF_0LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_16382_10 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA---_0LG0RF_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_16382_11 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RC_1RE1RG_1LF0LA_0LA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16382_12 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LB0RC_1LA0LG_0LB1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RB0LC_1RA0RG_0RB1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=11001 d1=01001 d1a=- *)
Lemma sbc7_16382_13 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LB1RB_0LA1LB_1LE0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RB1LB_0RA1RB_1RE0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [1] [1;0] [1] [1;1;0;0;1] [0;1;0;0;1] [1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=01110 d1=01010 d1a=- *)
Lemma sbc7_16382_14 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1RE1RB_0LA1LB_1LE0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1LE1LB_0RA1RB_1RE0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;1;1;1;0] [0;1;0;1;0] [1;0;1;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
