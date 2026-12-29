(* SBC7_7861.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7861) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7861_00 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RE0LD_1LB0RC_0RF---_1RG0RC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_1LE0RD_1RB0LC_0LF---_1LG0LC_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7861_01 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RE0LD_1LB0RC_0RF---_1RG1RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_1LE0RD_1RB0LC_0LF---_1LG1LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7861_02 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RE0LD_1LB1LE_0RF---_1RG0RC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_1LE0RD_1RB1RE_0LF---_1LG0LC_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7861_03 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RE1LD_1LB0LC_0RF0RF_1LF1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_1LE1RD_1RB0RC_0LF0LF_1RF1LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7861_04 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7861_05 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7861_06 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7861_07 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7861_08 : ~halts (TM_from_str "1RB1LD_0LC0RA_0RD1LC_1LF1RE_0RC0LB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LA_0LD1RC_1RF1LE_0LC0RB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7861_09 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LA1RC_1LE0LA_1LF0RF_1LG1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LA_1RA1LC_1RE0RA_1RF0LF_1RG1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_7861_10 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LF1RD_0RE---_1LF0RG_0LG0LB_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7861_11 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LF1RD_0RE---_1LF0RG_0LG0RB_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7861_12 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RF1LD_0LE1RF_1LB---_0RG0RE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7861_13 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RF1LD_0LE1RF_1LB---_0RG0RE_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7861_14 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RF1LD_1RC0LE_1LA1RG_1RE---_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
