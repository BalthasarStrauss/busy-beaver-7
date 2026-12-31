(* SBC7_19014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19014_00 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RA_0LA0RG_0LF0RD_0LB0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19014_01 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RA_0LA1RC_0LF0RG_0LB1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19014_02 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_0LA0RB_0LF---_0LB0LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19014_03 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_0LA0RB_0LF---_0LB0LB_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19014_04 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_0LA0RB_0LF---_0LB0LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19014_05 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_0LA0RB_0LF---_1RE0LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19014_06 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_0LA0RB_0LF---_1RE0LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19014_07 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_1LB---_0LF0LA_0LD0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD1LG_1RB---_0RF0RA_0RD0RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19014_08 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD0LG_0LE1RA_---1RF_0LC0RA_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19014_09 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD1RA_0LB1LB_0LF0RG_1RB0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19014_10 : ~halts (TM_from_str "1RB0RE_0RC1LF_0LD0LB_1LA1RG_1RD0LF_1LC1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19014_11 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD---_1RE1LG_1RF0LB_0RA0LD_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19014_12 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD0RA_0LE0LB_1RB0LB_1LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD0LA_0RE0RB_1LB0RB_1RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19014_13 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD0RD_0LA1LB_0LF0LE_1LG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD0LD_0RA1RB_0RF0RE_1RG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19014_14 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD0RF_1LA---_1LG0LD_0LA0LE_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD0LF_1RA---_1RG0RD_0RA0RE_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
