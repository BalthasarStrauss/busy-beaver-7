(* SBC7_2770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2770_00 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LA0LD_1LE1LF_0RD0LC_1LA---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RA0RD_1RE1RF_0LD0RC_1RA---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2770_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LD1RA_1RE1LC_0RF1LB_1RC1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2770_02 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LD1RC_0RA1RE_1LF0LF_1LB1LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RD1LC_0LA1LE_1RF0RF_1RB1RE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2770_03 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LE0RA_1LC1RE_1RF1RB_0RD0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2770_04 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LE0RA_1LC1RE_1RF1RB_0RD1LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2770_05 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LE0RD_1LF1RE_1LA0RA_0LC0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RE0LD_1RF1LE_1RA0LA_0RC0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2770_06 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LE1LD_1LB1LF_1LF---_1LA0LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RE1RD_1RB1RF_1RF---_1RA0RA_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1111 d1=1011 d1a=01 *)
Lemma sbc7_2770_07 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LE1LD_1LE---_1RF1LB_0RB0RA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RE1RD_1RE---_1LF1RB_0LB0LA_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1] [1;0;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1111 d1=1101 d1a=- *)
Lemma sbc7_2770_08 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LE1LD_1LE---_1RF1LB_0RB0RA_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RE1RD_1RE---_1LF1RB_0LB0LA_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2770_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF0RD_1LB0LE_0RB---_1LA1RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF0LD_1RB0RE_0LB---_1RA1LE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2770_10 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1RA_0RB0LE_0LF---_1RD1LB_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1LA_0LB0RE_0RF---_1LD1RB_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2770_11 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1RA_0RB0LE_0LF---_1RD1LB_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1LA_0LB0RE_0RF---_1LD1RB_0RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_2770_12 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LG0LD_1RE0LC_1RF---_1RA1LF_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2770_13 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LG1LD_1LE---_0LF0LF_0LB1RC_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RG1RD_1RE---_0RF0RF_0RB1LC_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2770_14 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LG1LD_1LE---_0LF0LF_0LB1RF_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RG1RD_1RE---_0RF0RF_0RB1LF_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
