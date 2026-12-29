(* SBC7_6938.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6938) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_6938_00 : ~halts (TM_from_str "1RB1LA_0LA0LC_---1LD_1RE0LA_1LC0RF_0RD1RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0RC_---1RD_1LE0RA_1RC0LF_0LD1LG_0LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_6938_01 : ~halts (TM_from_str "1RB1LA_0LA0LC_---1LD_1RE0LA_1LC1LF_0RD1RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0RC_---1RD_1LE0RA_1RC1RF_0LD1LG_0LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_6938_02 : ~halts (TM_from_str "1RB1LA_0LA0LC_---1LD_1RE0LG_1RF0RE_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_6938_03 : ~halts (TM_from_str "1RB1LA_0LA0LC_---1LD_1RE0LG_1RF0RE_1LD0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6938_04 : ~halts (TM_from_str "1RB1LA_0LA0LC_0LG0RD_1RE1LF_0RF---_1LG0RG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0RC_0RG0LD_1LE1RF_0LF---_1RG0LG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_6938_05 : ~halts (TM_from_str "1RB1LA_0LA0LC_0LG0RD_1RE1RF_0LF---_1RC0RF_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0RC_0RG0LD_1LE1LF_0RF---_1LC0LF_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6938_06 : ~halts (TM_from_str "1RB1LA_0LA0LC_0RE1LD_1RD1RE_1RF0RB_1RA1RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6938_07 : ~halts (TM_from_str "1RB1LA_0LA0LC_0RE1LD_1RE1LA_---0RF_1RG0RB_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6938_08 : ~halts (TM_from_str "1RB1LA_0LA0LC_0RE1LD_1RE1LA_---0RF_1RG1RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_6938_09 : ~halts (TM_from_str "1RB1LA_0LA0LC_1LF0RD_0RE1RB_1RC---_1LG0LF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0RC_1RF0LD_0LE1LB_1LC---_1RG0RF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6938_10 : ~halts (TM_from_str "1RB1LA_0LA0LC_1RE0LD_1RC1RA_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6938_11 : ~halts (TM_from_str "1RB1LA_0LA0LC_1RE0LD_1RC1RA_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6938_12 : ~halts (TM_from_str "1RB1LA_0LA0RC_0LD0RA_1RE1LF_1LE1LD_1LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_0RD0LA_1LE1RF_1RE1RD_1RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_6938_13 : ~halts (TM_from_str "1RB1LA_0LA0RC_0LD1RC_1LE1RG_0LF0LE_1RF1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_0RD1LC_1RE1LG_0RF0RE_1LF1RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6938_14 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_0LE1LF_1RC0RD_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_0RE1RF_1LC0LD_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
