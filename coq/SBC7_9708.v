(* SBC7_9708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LC_0RE1RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LC_0RE1RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LC_0RE1RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_0RE0LF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_0RE0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_0RE1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_0RE1RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_0RE1RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_0RE1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_0RE1RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9708_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_1RE1RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9708_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA1LD_0RB0LG_0RF0RB_1LG0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA1RD_0LB0RG_0LF0LB_1RG0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9708_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA1LD_0RB1LA_1LC0RD_1LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA1RD_0LB1RA_1RC0LD_1RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9708_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA1LD_0RB1LA_1LC0RD_1LG---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA1RD_0LB1RA_1RC0LD_1RG---_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9708_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA1RD_1LB1RB_0RD0RB_0LG0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA1LD_1RB1LB_0LD0LB_0RG0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
