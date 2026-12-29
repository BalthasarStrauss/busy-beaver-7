(* SBC7_6762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_6762_00 : ~halts (TM_from_str "1RB0RG_1LC0RG_1RB0LD_1LE1LD_1LF1LB_1LB---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1LB0RD_1RE1RD_1RF1RB_1RB---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6762_01 : ~halts (TM_from_str "1RB0RG_1LC0RG_1RE0LD_1LC0LE_0LA0RF_1RA1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6762_02 : ~halts (TM_from_str "1RB0RG_1LC0RG_1RF0LD_1LE0RC_0LC0LB_0RA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1LF0RD_1RE0LC_0RC0RB_0LA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6762_03 : ~halts (TM_from_str "1RB0RG_1LC0RG_1RF0LD_1LE0RG_0LC0LB_0RA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1LF0RD_1RE0LG_0RC0RB_0LA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_6762_04 : ~halts (TM_from_str "1RB0RG_1LC0RG_1RF1LD_1LE0RG_0LC0LB_0RA0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1LF1RD_1RE0LG_0RC0RB_0LA0RC_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_6762_05 : ~halts (TM_from_str "1RB0RG_1LC0RG_1RF1LD_1LE1LF_0LC0LB_0RA0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1LF1RD_1RE1RF_0RC0RB_0LA0RC_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6762_06 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LE0RD_0LC1RC_1RF1LD_0RA---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_6762_07 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LF1RD_---0RE_1LB0RB_0LA0LC_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0RF1LD_---0LE_1RB0LB_0RA0RC_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6762_08 : ~halts (TM_from_str "1RB0RG_1LC1LA_0RF1RD_0LE1RE_1RC0LC_1LD1RA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6762_09 : ~halts (TM_from_str "1RB0RG_1LC1LA_1LD0RD_0LF0RE_0RC---_1RE1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_1RD0LD_0RF0LE_0LC---_1LE1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6762_10 : ~halts (TM_from_str "1RB0RG_1LC1LA_1LE0LD_0LE---_1RF0LB_1LE0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_1RE0RD_0RE---_1LF0RB_1RE0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_6762_11 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RA1LD_1LE1RA_1LF---_0LC0LE_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_1LA1RD_1RE1LA_1RF---_0RC0RE_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6762_12 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LB_0LA0RE_1RF0LD_0RD0RF_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6762_13 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LB_0LA0RE_1RF1RA_0RD0RF_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6762_14 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RF0LD_1LE1LF_0LC0LE_0RA---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_1LF0RD_1RE1RF_0RC0RE_0LA---_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
