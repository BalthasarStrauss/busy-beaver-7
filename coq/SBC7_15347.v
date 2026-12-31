(* SBC7_15347.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15347) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15347_00 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RE_1LB0RC_1RF1RB_0LA0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15347_01 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RE_1LB0RC_1RF1RB_0LA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15347_02 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RE_1RE0RC_1RF0RF_0LA0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15347_03 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RE_1RE0RC_1RF0RF_0LA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15347_04 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RE_1RE0RC_1RF1RB_0LA0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15347_05 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RE_1RE0RC_1RF1RB_0LA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15347_06 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RF_1LE0RC_0LA0LA_1LB0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [0] [0;0;1] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15347_07 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RF_1LE0RC_0LA0RG_1LB0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [0] [0;0;1] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15347_08 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RG_1RE0RC_1RF0RF_0LA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15347_09 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD1RG_1RE0RC_1RF1RB_0LA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15347_10 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0LF_0LE0LD_1RF1LC_0RA---_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0RF_0RE0RD_1LF1RC_0LA---_0LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15347_11 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RD_0LE0RD_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15347_12 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RD_0LE0RG_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15347_13 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RD_0LE1RF_0RF1LC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LD_0RE1LF_0LF1RC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15347_14 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RD_0LE1RF_1RB1LC_0LA1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA1LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
