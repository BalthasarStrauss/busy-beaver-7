(* SBC7_3143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3143_00 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LD1RC_0RF0RE_0RA1LF_0LB1LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3143_01 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LD1RC_1RB1LE_1LF---_0LB1RB_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RD1LC_1LB1RE_1RF---_0RB1LB_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3143_02 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LD1RD_1RE0LF_1LD0RA_0RB0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3143_03 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LE1RD_1RE0LF_1LD0RA_1RC0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3143_04 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LF1RD_0RE---_1LB1LC_1RG0LE_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3143_05 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LF1RD_1LC0LA_1LD---_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RF1LD_1RC0RA_1RD---_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3143_06 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD0RB_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3143_07 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD0RB_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3143_08 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD0RC_1LD1LE_0LF1RB_1LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LD0LC_1RD1RE_0RF1LB_1RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3143_09 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD1LC_1LA1RA_0LC1RF_0RD---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3143_10 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD1RC_1LA0RE_1RB1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3143_11 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD1RC_1LE0RA_0RF0LE_0LD1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3143_12 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1LD_0LC0LE_0RF1LB_1RA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3143_13 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1LD_0RA0LD_0RF0RE_1LB1RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3143_14 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1LD_0RE0LE_0RF1LB_1RA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
