(* SBC7_5603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5603_00 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE1LA_0RE1LC_0LB0RF_1RA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5603_01 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE1LA_0RE1LC_0LB0RF_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5603_02 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE1LA_0RE1LC_1LA0RF_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5603_03 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE1LA_0RE1LC_1LA0RF_1RA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5603_04 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE1LA_0RE1LC_1LA0RF_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5603_05 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE1RB_0RG1LB_1RF1RE_0RA---_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_5603_06 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE1RB_1RG1LB_0RA1RF_---0RC_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=11 *)
Lemma sbc7_5603_07 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RF0RB_1LE0LF_0LB0RC_0RA1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5603_08 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RF0RD_0RF1LE_0LB1LA_1RA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5603_09 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RF1LA_---0LE_0RC0LB_1LE0RG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_1LF1RA_---0RE_0LC0RB_1RE0LG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5603_10 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RF1LA_---0LE_0RC0LB_1LE1RG_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_1LF1RA_---0RE_0LC0RB_1RE1LG_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5603_11 : ~halts (TM_from_str "1RB0RD_1LC0LE_---0RA_1LE0RF_0LF0LB_0LG0RF_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_---0LA_1RE0LF_0RF0RB_0RG0LF_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5603_12 : ~halts (TM_from_str "1RB0RD_1LC0LE_---0RA_1LE0RF_0LF0LB_0LG1RA_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_---0LA_1RE0LF_0RF0RB_0RG1LA_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5603_13 : ~halts (TM_from_str "1RB0RD_1LC0LE_---0RA_1LE0RF_0LF0LB_0LG1RA_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_---0LA_1RE0LF_0RF0RB_0RG1LA_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5603_14 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD0LC_1RE0LA_0RF---_1RG---_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_0RD0RC_1LE0RA_0LF---_1LG---_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
