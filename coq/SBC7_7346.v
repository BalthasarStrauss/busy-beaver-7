(* SBC7_7346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7346_00 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD---_0RE1RB_1LE1LF_0LG0RE_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD---_0LE1LB_1RE1RF_0RG0LE_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7346_01 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD---_0RE1RB_1LE1LF_1RE0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD---_0LE1LB_1RE1RF_1LE0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7346_02 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LE_1RB1LE_0LG0LF_1LD---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RE_1LB1RE_0RG0RF_1RD---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7346_03 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LE_1RB1LE_0LG0LF_1LD---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RE_1LB1RE_0RG0RF_1RD---_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7346_04 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LG_1RB1LE_0LF0LC_0LA0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RG_1LB1RE_0RF0RC_0RA0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7346_05 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LG_1RB1LE_0LF0LC_0LA0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RG_1LB1RE_0RF0RC_0RA0LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7346_06 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD1RG_1RB1LE_0LF0LC_0LA0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD1LG_1LB1RE_0RF0RC_0RA0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7346_07 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD1RG_1RB1LE_0LF0LC_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD1LG_1LB1RE_0RF0RC_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_7346_08 : ~halts (TM_from_str "1RB1LB_1RC0RD_1RD1RG_1LE0RB_1LA0LF_---0LG_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7346_09 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD0LC_1LE1RG_0LF0RC_1RC0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7346_10 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD0LD_1LE1RG_0LF0RC_1RC1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7346_11 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD0LE_0LE---_0RF1LG_1LB0RA_1RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7346_12 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD0LE_1LB---_0RG1LF_1RG1LB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7346_13 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD0LE_1LB---_0RG1LF_1RG1LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7346_14 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD0RG_1LE0RE_0LA0LF_1LE0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
