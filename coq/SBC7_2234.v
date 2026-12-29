(* SBC7_2234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_00 : ~halts (TM_from_str "1RB0LC_1LB0RA_0RD---_1LE1RG_0LF0RC_1RC0LA_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_01 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD0RE_1RC0LA_1RF0LA_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_02 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD0RE_1RC0LA_1RF0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_03 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD0RE_1RC0LA_1RF1RD_0LE0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_04 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE0RG_0RG0LF_1LA---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE0LG_0LG0RF_1RA---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_05 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE0RG_1RB0LF_1LA---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE0LG_1LB0RF_1RA---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_06 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1RB_0RG0LF_1LA1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1LB_0LG0RF_1RA1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_07 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1RB_1RB0LF_1LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1LB_1LB0RF_1RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_08 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1RB_1RB0LF_1LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1LB_1LB0RF_1RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_09 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1RB_1RB0LF_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1LB_1LB0RF_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_10 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1RB_1RB0LF_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1LB_1LB0RF_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_11 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1RB_1RB0LF_1LA0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1LB_1LB0RF_1RA0RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_12 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1RB_1RB0LF_1LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1LB_1LB0RF_1RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_13 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1RB_1RB0LF_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1LB_1LB0RF_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2234_14 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1RB_1RB0LF_1LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1LB_1LB0RF_1RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
