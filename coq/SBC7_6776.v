(* SBC7_6776.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6776) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_00 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RG0LD_1RE1RF_1LF---_0RA0LC_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LA1LE_0LA0LF_1LD0LC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RA1RE_0RA0RF_1RD0RC_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LA1LE_0LA0LF_1LD0LC_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RA1RE_0RA0RF_1RD0RC_1LG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LA1LE_0RA0LF_1LD0LC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RA1RE_0LA0RF_1RD0RC_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LF_0RD0LC_1LA0LE_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE1RF_0LD0RC_1RA0RE_0LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LF_0RD0LC_1LA0LE_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE1RF_0LD0RC_1RA0RE_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6776_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LF_0RD0LC_1LA1LE_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE1RF_0LD0RC_1RA1RE_0LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6776_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LF_0RD0LC_1LA1LE_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE1RF_0LD0RC_1RA1RE_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_6776_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RA1LE_1LF0LC_1LD0RG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1LA1RE_1RF0RC_1RD0LG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0RD_1RE0LD_1LF0RB_1RB1LD_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6776_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_1RE0LD_1LF0RB_1RB1LD_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_1RE0LF_1LA0RB_1RB0LF_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_1RE0LF_1LF0RB_1RB0LF_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6776_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_1LC1LE_0RA0LF_1LD0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_1RC1RE_0LA0RF_1RD0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6776_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0RD_1RA0LC_1RF0RB_1LF1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0LD_1LA0RC_1LF0LB_1RF1RD_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.
