(* SBC7_19639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_19639_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LA_1LC0RB_1RD0RF_1RG1RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19639_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_1LF1LE_1RE0RB_0LG0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_1RF1RE_1LE0LB_0RG0RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19639_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_1LF1LE_1RE0RB_1LG0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_1RF1RE_1LE0LB_1RG0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19639_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_0RD0LC_1RE0RA_0RG1LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19639_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_0RD0LC_1RE0RA_0RG1LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19639_05 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_1RA0LC_0LE0RB_0RD1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19639_06 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RG_0RD0LC_1RF0RA_---0RA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19639_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RG_0RD0LC_1RF0RA_---0RA_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19639_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RG_0RD0LC_1RF0RA_---0RA_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19639_09 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RG_0RD0LC_1RF0RA_---1LB_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19639_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RG_0RD0LC_1RF0RA_---1LB_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19639_11 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD---_0LG1RB_0RF0LF_1RG0RB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19639_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD0RF_0RE1LD_0RB0LF_1LG0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19639_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD1LA_1LE1RF_0RG1RF_0RB0LC_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19639_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD1LA_1LE1RF_1RG1RF_0RB0LC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.
