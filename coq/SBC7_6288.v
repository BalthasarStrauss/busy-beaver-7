(* SBC7_6288.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6288) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6288_00 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RD0LB_1LE0LD_1RA0LB_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6288_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RD0LB_1LE0LD_1RA0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6288_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RD0LB_1LG1RE_0LF---_0RA0LD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6288_03 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RD1LB_1LE1RC_1LA1RF_---0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_0LD1RB_1RE1LC_1RA1LF_---0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6288_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RE1LD_0LB0LB_1RF1LE_---1RG_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6288_05 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RE1LD_1RC0LB_1RF1LE_---1RG_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6288_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RE1RD_0RE0LC_1LF1RA_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6288_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RF0LD_1RA0LE_1LC1RG_1RB1RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_6288_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RF1LA_1RC0RE_1RD1RA_0LA0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_6288_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RG0LD_1RA1LE_0RE0LF_0LG---_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=1 *)
Lemma sbc7_6288_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_1RE---_0RG0RF_1RB1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0RC_1LE---_0LG0LF_1LB1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_6288_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_1RE---_1RG0RF_1RB1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0RC_1LE---_1LG0LF_1LB1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6288_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0RC_1LE0RC_1LA1RF_---0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0LC_1RE0LC_1RA1LF_---0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6288_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA1RB_1LE0RC_1LA1RF_---0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA1LB_1RE0LC_1RA1LF_---0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=00 d1a=01 *)
Lemma sbc7_6288_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LB1LA_1RE0RE_0RF1RD_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.
