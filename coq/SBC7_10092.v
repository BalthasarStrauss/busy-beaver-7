(* SBC7_10092.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10092) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10092_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LC1RD_1LA1LD_0RE1RB_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RC1LD_1RA1RD_0LE1LB_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10092_01 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LC1RD_1LA1LD_1LG1RB_0LD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RC1LD_1RA1RD_1RG1LB_0RD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10092_02 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LC1RD_1LA1LD_1RA1RB_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RC1LD_1RA1RD_1LA1LB_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10092_03 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0LC_1RB0LC_1RF---_0RD0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_10092_04 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0LF_1LA1LD_1LG1RB_0LD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0RF_1RA1RD_1RG1LB_0RD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10092_05 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RA_1LB0LD_0RF0LB_0RG0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10092_06 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10092_07 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RG0RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10092_08 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RF_1LA1LD_0RE1RB_0LD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0LF_1RA1RD_0LE1LB_0RD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101111 d1a=1011 *)
Lemma sbc7_10092_09 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_0LA0LC_1LE0RF_1LG1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RA_0RA0RC_1RE0LF_1RG1LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [0;0;1;0;0;1] [1;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10092_10 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_0RA0LC_1RF---_1RD0RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10092_11 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_1RC0LC_1RF---_1RD0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10092_12 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_1RC0LC_1RF---_1RD0RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10092_13 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LD_1LA1LD_0RE1RB_0LD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RD_1RA1RD_0LE1LB_0RD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10092_14 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LD_1LA1LD_1LG1RB_0LD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RD_1RA1RD_1RG1LB_0RD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
