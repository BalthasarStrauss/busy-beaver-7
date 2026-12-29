(* SBC7_2779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2779_00 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LF1RD_0RG0LE_0LB0RF_1LD---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RF1LD_0LG0RE_0RB0LF_1RD---_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2779_01 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LF1RD_0RG0LE_0LB0RF_1RD---_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RF1LD_0LG0RE_0RB0LF_1LD---_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2779_02 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LF1RD_0RG0LE_0LB0RF_1RD---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RF1LD_0LG0RE_0RB0LF_1LD---_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2779_03 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LG1LD_0RE0LF_1LF1RD_0LB0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RG1RD_0LE0RF_1RF1LD_0RB0LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2779_04 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LG1LD_0RE0LF_1LF1RD_0LB0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RG1RD_0LE0RF_1RF1LD_0RB0LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2779_05 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LG1LD_0RE0LF_1LF1RD_0LB0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RG1RD_0LE0RF_1RF1LD_0RB0LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2779_06 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LG1LD_0RE0LF_1LF1RD_0LB0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RG1RD_0LE0RF_1RF1LD_0RB0LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2779_07 : ~halts (TM_from_str "1RB0LD_1LC1LA_1RE1LA_1LC1RF_1RD0RE_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2779_08 : ~halts (TM_from_str "1RB0LD_1LC1LA_1RE1LA_1LC1RG_1RG0RF_0RD---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_2779_09 : ~halts (TM_from_str "1RB0LD_1LC1LA_1RG0RB_1RE1LD_1RF0RC_1RA0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_2779_10 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE0LD_1LB0RC_---0RF_1RB1RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE0RD_1RB0LC_---0LF_1LB1LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2779_11 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RG0LD_0LE0RA_0RF0RD_1LB---_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_2779_12 : ~halts (TM_from_str "1RB0LD_1LC1LC_0LD0LB_1RE0LF_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2779_13 : ~halts (TM_from_str "1RB0LD_1LC1LC_1LD0RD_0LF1RE_0RC0RA_1RE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RC_1RD0LD_0RF1LE_0LC0LA_1LE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2779_14 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0LD_1RE1LC_1LF1RG_0RB1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
