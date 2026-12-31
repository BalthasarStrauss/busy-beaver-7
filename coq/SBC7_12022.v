(* SBC7_12022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12022_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1LD_0RG1RA_0RC0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12022_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1LD_1LG1RA_0RC0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12022_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1LD_1RG1RA_0RC0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12022_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE1LD_1LC0LB_---0RA_0LD0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12022_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG0LD_1LE0RA_1LA0LG_0LB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LG0RD_1RE0LA_1RA0RG_0RB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12022_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG0LD_1LE0RA_1LA0LG_0LD1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LG0RD_1RE0LA_1RA0RG_0RD1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12022_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG0LD_1LE1LG_1LA0LG_0RE---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LG0RD_1RE1RG_1RA0RG_0LE---_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12022_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG0LD_1LE1LG_1LA0LG_0RE---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LG0RD_1RE1RG_1RA0RG_0LE---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12022_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG0LD_1LE1RF_1LA0LG_0LB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LG0RD_1RE1LF_1RA0RG_0RB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12022_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG1LD_0LE1LD_1RE1RF_0RG0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12022_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG1LD_0RE1LE_1RA0LF_1LC0LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12022_11 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE0RG_1RB0LD_1RC0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12022_12 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE1LC_1RB0LD_1RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12022_13 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE1LC_1RB1RD_1RC0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12022_14 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE1LC_1RB1RD_1RC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.
