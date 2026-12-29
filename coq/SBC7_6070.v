(* SBC7_6070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6070_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0RA_1LF0RE_1LC---_1RG0LD_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6070_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0RE_1LA1RE_1LA1LF_0LC---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6070_02 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD1RD_1RG1LE_1LC1RF_---0LA_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_6070_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD1RF_---1LE_1RF0LF_0LB0RA_1LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6070_04 : ~halts (TM_from_str "1RB0RE_1RC0RG_0RD1LA_1LE1RB_0LF0RC_1RC1LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6070_05 : ~halts (TM_from_str "1RB0RE_1RC0RG_0RD1LA_1LE1RF_0LF0RC_1RC1LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6070_06 : ~halts (TM_from_str "1RB0RE_1RC0RG_0RD1LA_1RE0LF_0LD0RA_1LD1LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6070_07 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD---_1LE1LD_1RF0LF_0LD1LG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD---_1RE1RD_1LF0RF_0RD1RG_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6070_08 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LE_1LF0LE_0LF1LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6070_09 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LE_1RF0LE_0LF1LC_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6070_10 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RE_1RF0LC_0LB---_0LC0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6070_11 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RE_1RF0LC_0LB---_0LD0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6070_12 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RE_1RF0LC_0LB---_0LE0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6070_13 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RE_1RF0LC_0LB---_0LF0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6070_14 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RE_1RF0LC_0LB---_1LC0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
