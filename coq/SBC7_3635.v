(* SBC7_3635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3635_00 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD1LF_1LE1RG_0RC0RE_0LB1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3635_01 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD1RE_1LE1RF_0LB0RG_1LD1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3635_02 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD1RE_1LE1RF_0LB0RG_1RA---_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3635_03 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD1RE_1LE1RF_0LB0RG_1RA---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3635_04 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD1RE_1LE1RF_0LB1LD_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3635_05 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RD_0RA0LE_1LF0LC_1RG1LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3635_06 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RG_1LF0LA_1LD---_1RF1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3635_07 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RG_1RA0LB_---1LF_1RF1RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_3635_08 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RA_1LA0LC_1LG0LF_---1LE_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD0LA_1RA0RC_1RG0RF_---1RE_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_3635_09 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RB_1RE0RG_1LF1RF_0LB0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3635_10 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1LE_1LC1RA_0LG0LF_---0RA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD1RE_1RC1LA_0RG0RF_---0LA_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3635_11 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1RF_0LE---_0LA1LE_1RG0RG_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_3635_12 : ~halts (TM_from_str "1RB0LE_1RC0LD_0LB0RA_1RF1RE_1LC1RD_0RG---_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_3635_13 : ~halts (TM_from_str "1RB0LE_1RC0LD_0LB0RE_1RE1LD_1LC1RF_0RG1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_3635_14 : ~halts (TM_from_str "1RB0LE_1RC0LD_0LB1LE_1RA1LC_0RG0RF_---1RE_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.
