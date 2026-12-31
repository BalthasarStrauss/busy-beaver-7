(* SBC7_20091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20091_00 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RC0LC_1LF1RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20091_01 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RG_1LE0RC_0LA1LF_0LG1LB_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LG_1RE0LC_0RA1RF_0RG1RB_0RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20091_02 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RF_0RE0LG_1LF0RG_0LA0RD_1LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E F [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20091_03 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RG_1LE0RC_1RA1LF_0RG1LF_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20091_04 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RB_1RE0LE_0RF1LG_1LG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20091_05 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20091_06 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_20091_07 : ~halts (TM_from_str "1RB1RC_0RC0LA_1RD0LE_1LE1LA_0LF0RF_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RA_1LD0RE_1RE1RA_0RF0LF_0LA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G D [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20091_08 : ~halts (TM_from_str "1RB1RC_0RC0LB_0LD1RE_1LE1LF_1RG0RA_1LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RB_0RD1LE_1RE1RF_1LG0LA_1RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20091_09 : ~halts (TM_from_str "1RB1RC_0RC0LB_0LD1RG_1LE0LA_1RA1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RB_0RD1LG_1RE0RA_1LA1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20091_10 : ~halts (TM_from_str "1RB1RC_0RC0LB_0LD1RG_1LE0LA_1RF1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RB_0RD1LG_1RE0RA_1LF1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20091_11 : ~halts (TM_from_str "1RB1RC_0RC0LC_0LD1RG_0RE1RE_1LF---_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20091_12 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0LE_0LA0RB_0RF---_1LE1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20091_13 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1LE_0LA0RB_0RF---_1RG0LE_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20091_14 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RD0RF_1LA0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
