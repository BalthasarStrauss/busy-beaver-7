(* SBC7_12340.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12340) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12340_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1LE1RC_1RF0LF_1LD0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1RE1LC_1LF0RF_1RD0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12340_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1LE1RC_1RF0LF_1LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1RE1LC_1LF0RF_1RD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12340_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RG_1RE1LF_---1RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12340_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1RE0LD_1RF0RA_0RE0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12340_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1RE0LD_1RF0RA_0RE0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12340_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1RE0LD_1RF0RB_0RE1LE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12340_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1RE0LD_1RF1RA_0RE0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12340_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1RE0LD_1RF1RA_0RE0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12340_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0RD_1LA1RC_1RA1LF_0LC0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_12340_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0RD_1LA1RC_1RA1LF_1RD0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12340_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0RD_1LA1RC_1RA1LF_1RE0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12340_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_1RE0RB_0RD1LB_0LE0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_1LE0LB_0LD1RB_0RE0RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12340_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LG0LD_1LE---_0LF0RC_0RB0RB_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12340_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LG1RD_---1RE_0LF1RD_0RB0RB_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12340_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RA0LD_1LE0RF_0LF0LE_1RC0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LA0RD_1RE0LF_0RF0RE_1LC0RD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
