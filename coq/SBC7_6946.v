(* SBC7_6946.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6946) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6946_00 : ~halts (TM_from_str "1RB1LA_0LC0LD_0RF1RD_0RE0RG_1RF1RC_0LA0RD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6946_01 : ~halts (TM_from_str "1RB1LA_0LC0LD_1RE1LA_0RE1LC_---0RF_1RG1RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6946_02 : ~halts (TM_from_str "1RB1LA_0LC0LD_1RE1LA_0RF1LC_---1RF_1RG0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=11 *)
Lemma sbc7_6946_03 : ~halts (TM_from_str "1RB1LA_0LC0LD_1RE1LA_1RG1LB_1RF---_0RA0RD_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6946_04 : ~halts (TM_from_str "1RB1LA_0LC0LD_1RG1LA_0RF1LE_1RF1LA_---0RC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6946_05 : ~halts (TM_from_str "1RB1LA_0LC0LE_---1LD_1RA0LC_1LF0RE_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6946_06 : ~halts (TM_from_str "1RB1LA_0LC0LE_---1LD_1RA0LC_1RF1RE_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6946_07 : ~halts (TM_from_str "1RB1LA_0LC0LE_0RG1RD_1LB---_0LF1RC_1RE1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RE_0LG1LD_1RB---_0RF1LC_1LE1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6946_08 : ~halts (TM_from_str "1RB1LA_0LC0LE_1LG0RD_1RE0LC_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RE_1RG0LD_1LE0RC_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6946_09 : ~halts (TM_from_str "1RB1LA_0LC0LE_1RF0RD_1LE---_0RA1LB_0RG0RF_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6946_10 : ~halts (TM_from_str "1RB1LA_0LC0LF_0RC0RD_1RE0LG_1LA0RG_---1LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_0LC0LD_1LE0RG_1RA0LG_---1RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6946_11 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0LD_0RE---_1RF1LC_0RC0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0RD_0LE---_1LF1RC_0LC0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6946_12 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_0LG0LF_1LD0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_0RG0RF_1RD0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6946_13 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_0RA0LF_1LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_0LA0RF_1RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6946_14 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_0RA0LF_1LD0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_0LA0RF_1RD0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
