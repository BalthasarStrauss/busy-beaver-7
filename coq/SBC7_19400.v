(* SBC7_19400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19400_00 : ~halts (TM_from_str "1RB1LC_0LC---_0LE0LD_0RE0LC_1RF1LG_0RG1RA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0RE0RD_0LE0RC_1LF1RG_0LG1LA_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19400_01 : ~halts (TM_from_str "1RB1LC_0LC---_0RD1LD_1RE0LG_1RA1RF_0RC0LC_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19400_02 : ~halts (TM_from_str "1RB1LC_0LC---_0RD1LD_1RE0LG_1RA1RF_0RC0LC_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19400_03 : ~halts (TM_from_str "1RB1LC_0LC---_1LD0LC_1RE0RG_0RA0RF_1RD0LC_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19400_04 : ~halts (TM_from_str "1RB1LC_0LC---_1LD0LC_1RE0RG_0RA0RF_1RD1RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19400_05 : ~halts (TM_from_str "1RB1LC_0LC---_1LD0LC_1RE0RG_0RA0RF_1RD1RB_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19400_06 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RE0LG_1LF0RC_0LA0RD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LE0RG_1RF0LC_0RA0LD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19400_07 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RE0RB_0LF0RC_1RG0LE_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LE0LB_0RF0LC_1LG0RE_1RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19400_08 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RE0RB_1LF0RC_0LA1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LE0LB_1RF0LC_0RA1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19400_09 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RE1LE_1LF0RC_0LA1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LE1RE_1RF0LC_0RA1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_19400_10 : ~halts (TM_from_str "1RB1LC_0LC---_1LG1LD_0RE0LC_1RA1RF_0LA0RD_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RG1RD_0LE0RC_1LA1LF_0RA0LD_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19400_11 : ~halts (TM_from_str "1RB1LC_0LC---_1LG1RD_0RE0LG_1LF0RC_0LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RG1LD_0LE0RG_1RF0LC_0RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19400_12 : ~halts (TM_from_str "1RB1LC_0LC---_1RD1LC_1RF0RE_1RF1LB_1RA0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19400_13 : ~halts (TM_from_str "1RB1LC_0LC---_1RD1LC_1RG0RE_0LF1LB_0RD0LA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19400_14 : ~halts (TM_from_str "1RB1LC_0LC---_1RF0LD_1LE0RG_0RA0LA_1RD0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [0] [0;1] [0] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.
