(* SBC7_4979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_00 : ~halts (TM_from_str "1RB0RB_0RC1LF_0LD0RG_0LE---_1LF1RE_1RC0LE_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_01 : ~halts (TM_from_str "1RB0RB_0RC1LF_0LD1RG_1LE---_1RB1LE_1RC0LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_02 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0LF_0LE---_1RB0LB_0RG0RA_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_03 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE---_1RA0LB_1RC1LG_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_04 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE0LG_1RA0LB_1RC1LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_05 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE1LG_1RA0LB_1RC1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_06 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE1LG_1RA0LB_1RC1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_07 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE1LG_1RA0LB_1RC1LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_08 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE1LG_1RA0LB_1RC1LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4979_09 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RG_0RD0LE_1LF---_1RC1LD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_10 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RB_0LE---_1LB1LF_0LG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LB_0RE---_1RB1RF_0RG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_11 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RB_0LE---_1RB1LF_0LG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LB_0RE---_1LB1RF_0RG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_12 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LE---_1RB0LB_0LG0RA_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_13 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LE---_1RB0LB_0RG0RA_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4979_14 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LE0LG_1RB1LD_---0RA_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
