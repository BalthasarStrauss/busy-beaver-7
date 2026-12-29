(* SBC7_5551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5551_00 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5551_01 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5551_02 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5551_03 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5551_04 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LG_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5551_05 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB1LD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB1RD_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5551_06 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB1RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5551_07 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5551_08 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5551_09 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5551_10 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RA_0LE0RF_1RB1LD_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5551_11 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RA_0LE0RF_1RB1RC_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5551_12 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RA_0LE0RF_1RG1RC_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5551_13 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RA_0LE0RG_1RB0LF_0RC0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5551_14 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RA_0LE0RG_1RB0LF_0RC0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
