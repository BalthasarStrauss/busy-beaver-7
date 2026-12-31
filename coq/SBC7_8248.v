(* SBC7_8248.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8248) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8248_00 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_---0LE_1LF1LB_1LC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_---0RE_1RF1RB_1RC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8248_01 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_---0LE_1LF1LB_1LC0LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_---0RE_1RF1RB_1RC0RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8248_02 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_---0LE_1LF1LB_1LC0LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_---0RE_1RF1RB_1RC0RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8248_03 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_---0LE_1LF1LB_1LC0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_---0RE_1RF1RB_1RC0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_8248_04 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RD0RA_0LE0RG_1LF1LE_1RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LD0LA_0RE0LG_1RF1RE_1LB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_8248_05 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RD0RA_0LE1RA_1LF0RA_0RF0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_8248_06 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RD0RA_0LE1RG_1LF1LE_1RB0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LD0LA_0RE1LG_1RF1RE_1LB0RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8248_07 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RF1RA_1RE0LD_0LA0RC_0LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8248_08 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RF1RA_1RE0LD_0LA0RC_1RB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_8248_09 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RG0RA_0LE---_1LF1LE_1RB0LG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LG0LA_0RE---_1RF1RE_1LB0RG_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_8248_10 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RG0RD_0LF0LE_1LF---_1LA0LG_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LG0LD_0RF0RE_1RF---_1RA0RG_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8248_11 : ~halts (TM_from_str "1RB1LD_1LC0RD_---0RA_0LE0RF_1RF0LA_0RG1LB_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8248_12 : ~halts (TM_from_str "1RB1LD_1LC0RD_---1RB_1LE1RF_0LA0RF_0LC0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_---1LB_1RE1LF_0RA0LF_0RC0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8248_13 : ~halts (TM_from_str "1RB1LD_1LC0RD_---1RB_1LE1RF_0LA0RF_1LC0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_---1LB_1RE1LF_0RA0LF_1RC0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_8248_14 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE0RC_0RB1LF_0LG---_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE0LC_0LB1RF_0RG---_0LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
