(* SBC7_6424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_6424_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1LE_1RF1LC_1RB0LD_1RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_6424_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1LE_1RF1LC_1RB0LD_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_6424_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1LE_1RF1LC_1RE0LD_1RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_6424_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_0LE1LD_0LF0RE_1RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_6424_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_0LE1LD_0LF1RA_1RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_6424_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_0LE1LD_0LF1RA_1RA0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6424_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_0LE1LD_1RB1RE_1RA1RG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_6424_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_1RF0LE_0RE1LB_1LG0RC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=010110 d1=010010 d1a=01001 *)
Lemma sbc7_6424_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RD_0RA1LE_1LC0RC_0RG0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=010110 d1=010010 d1a=01001 *)
Lemma sbc7_6424_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RD_0RA1LE_1LC0RC_1RG0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=010110 d1=010010 d1a=01001 *)
Lemma sbc7_6424_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RD_0RA1LE_1LC0RC_1RG1RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6424_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0LE1LD_0RC1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6424_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0RE1LB_1LF---_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_6424_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RA0LF_0LE0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LA0RF_0RE0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6424_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RA0LF_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LA0RF_1LB0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.
