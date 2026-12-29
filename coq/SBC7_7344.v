(* SBC7_7344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7344_00 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD1RG_1LE1RE_0RC0LF_0LA1RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7344_01 : ~halts (TM_from_str "1RB1LB_1RC0LG_0LD1RE_0RE0LA_1LF---_1RD0RG_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_7344_02 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0LG_0RB0LE_1LA0LF_1RC---_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7344_03 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RE_---0LA_1RF1LF_1RA0RB_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7344_04 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RE_1RD0LA_1RF---_1RA0RG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7344_05 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD1LA_0LE1LD_1RF0LC_1RB1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD1RA_0RE1RD_1LF0RC_1LB1LB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7344_06 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0LG_0LE0LA_1RG0RF_0RE---_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7344_07 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0RC_0LE0RF_---1RF_1LB1RG_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7344_08 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0RC_1RE0RB_1RF0LA_0LE---_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_7344_09 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD1LE_1LC0RB_---0LF_0LD1LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1LD1RE_1RC0LB_---0RF_0RD1RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7344_10 : ~halts (TM_from_str "1RB1LB_1RC0RA_0RD0RF_0LE0LC_1LA0LE_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_7344_11 : ~halts (TM_from_str "1RB1LB_1RC0RA_0RD0RF_0LE0LE_1LA0LE_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7344_12 : ~halts (TM_from_str "1RB1LB_1RC0RA_0RD0RF_0LE1RD_1LA0LE_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_7344_13 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LB0RD_1LE1RB_1LF1LG_1LC0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RB0LD_1RE1LB_1RF1RG_1RC0RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7344_14 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD0RA_0RA0LE_0LC0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD0LA_0LA0RE_0RC0RF_1RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
