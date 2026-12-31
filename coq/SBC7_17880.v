(* SBC7_17880.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17880) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_17880_00 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1LD_1RA1LF_1RA0LF_1RG0LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE1RD_1LA1RF_1LA0RF_1LG0RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17880_01 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_0LE0RC_1LF0LE_1RG0LC_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LF0RD_0RE0LC_1RF0RE_1LG0RC_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17880_02 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_0LE0RC_1LF1LA_1RG0LC_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LF0RD_0RE0LC_1RF1RA_1LG0RC_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17880_03 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_0LE0RC_1LF1LD_1RG0LC_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LF0RD_0RE0LC_1RF1RD_1LG0RC_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17880_04 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RF0LD_1LE1LE_1LC0LB_1RG0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RA_1LF0RD_1RE1RE_1RC0RB_1LG0LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17880_05 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RA1LD_0LE1LF_1RE1RC_0LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LA1RD_0RE1RF_1LE1LC_0RG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17880_06 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RA1LD_1RA1LE_0LF0LA_1LG0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LA1RD_1LA1RE_0RF0RA_1RG0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17880_07 : ~halts (TM_from_str "1RB0RC_0LC0RC_0LD1RD_1LE0RA_0LF1LB_1LG0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_0RD1LD_1RE0LA_0RF1RB_1RG0LF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17880_08 : ~halts (TM_from_str "1RB0RC_0LC0RC_0LD1RD_1LE0RA_1LF1LB_1LG1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_0RD1LD_1RE0LA_1RF1RB_1RG1LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17880_09 : ~halts (TM_from_str "1RB0RC_0LC0RC_0LD1RD_1LE0RA_1LF1LB_1LG1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_0RD1LD_1RE0LA_1RF1RB_1RG1LC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17880_10 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RE0LD_1LE1LG_1LC0LF_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LE0RD_1RE1RG_1RC0RF_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17880_11 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF0LD_1LE0LG_1LC0LB_1LC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LF0RD_1RE0RG_1RC0RB_1RC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17880_12 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF0LD_1LE1LG_1LC0LB_1LC0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LF0RD_1RE1RG_1RC0RB_1RC0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_17880_13 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE1LD_0LB0LF_0RA1LC_0LG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LF_1LE1RD_0RB0RF_0LA1RC_0RG0LB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_17880_14 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RF0LD_1LE1LB_0LC0LB_0RA---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LF0RD_1RE1RB_0RC0RB_0LA---_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
