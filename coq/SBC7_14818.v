(* SBC7_14818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14818_00 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LE0RD_1RE---_0LF1RG_1LA1LB_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14818_01 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LE0RD_1RE---_0LF1RG_1RB1LB_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14818_02 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LF1RD_1RE0LE_0RC0RB_1RB0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011110 d1a=- *)
Lemma sbc7_14818_03 : ~halts (TM_from_str "1RB0RE_0LC1LG_1RF0LD_1LE0RC_0LB1RG_0RA---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RG_1LF0RD_1RE0LC_0RB1LG_0LA---_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14818_04 : ~halts (TM_from_str "1RB0RE_0LC1LG_1RF1LD_1RA0LD_0LE0RC_1RD---_1RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_14818_05 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RF0LD_0LE0RG_1LB0RF_1RA0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [1] [0;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14818_06 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RF0LD_0RE0RG_1LB1RC_1LB0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14818_07 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RF0LD_0RE0RG_1LB1RC_1LB0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14818_08 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14818_09 : ~halts (TM_from_str "1RB0RE_0LC1RB_0LD0RC_0RE0LG_1RF1LB_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LB_0RD0LC_0LE0RG_1LF1RB_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14818_10 : ~halts (TM_from_str "1RB0RE_0LC1RC_0LA0LD_0RE0LG_1RF1LC_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LC_0RA0RD_0LE0RG_1LF1RC_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14818_11 : ~halts (TM_from_str "1RB0RE_0LC1RC_0RF0LD_0LE1LG_1RC1LB_1LD1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LC_0LF0RD_0RE1RG_1LC1RB_1RD1LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14818_12 : ~halts (TM_from_str "1RB0RE_0LC1RC_1LA0LD_0LE---_0RC1RF_1LG0RG_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14818_13 : ~halts (TM_from_str "1RB0RE_0LC1RD_0LE0LD_1LC1LF_1LA---_0LG0RF_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LD_0RE0RD_1RC1RF_1RA---_0RG0LF_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14818_14 : ~halts (TM_from_str "1RB0RE_0LC1RD_0LE0LD_1LC1LF_1LA0LG_1LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LD_0RE0RD_1RC1RF_1RA0RG_1RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
