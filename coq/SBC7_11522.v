(* SBC7_11522.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11522) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11522_00 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RF1LD_0LE0LF_1LA0LB_0RG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LB_1LF1RD_0RE0RF_1RA0RB_0LG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11522_01 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RF1LD_1RA0LB_0RD0RA_1RG---_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11522_02 : ~halts (TM_from_str "1RB1RE_0LC0RC_0LD1RD_0LE0LC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11522_03 : ~halts (TM_from_str "1RB1RE_0LC0RC_0LD1RD_0LE0LE_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11522_04 : ~halts (TM_from_str "1RB1RE_0LC0RC_0LD1RD_0LE0RC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11522_05 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_0LE0RA_1RF---_1LG0LB_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_11522_06 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE0RA_0LF---_1LC1LG_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_11522_07 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1LC0LG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11522_08 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1RC0LG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11522_09 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1RC0LG_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_11522_10 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE1RA_0LF0RG_1LC1LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11522_11 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RG1LD_1LA0LC_0RF1LF_1RA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_11522_12 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RG1LD_1LA0LC_0RF1RF_1RA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11522_13 : ~halts (TM_from_str "1RB1RE_0LC0RC_1LD0RD_1LA0RE_1LA0LF_0LG1LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1RD0LD_1RA0LE_1RA0RF_0RG1RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11522_14 : ~halts (TM_from_str "1RB1RE_0LC0RC_1LD0RD_1LA0RG_0LG0LF_---1LC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1RD0LD_1RA0LG_0RG0RF_---1RC_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
