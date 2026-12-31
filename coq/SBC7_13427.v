(* SBC7_13427.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13427) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_13427_00 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RG_1LE1LB_1LA0LF_0LE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0LG_1RE1RB_1RA0RF_0RE---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_13427_01 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RG_1LE1RF_1LA0LE_1RB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0LG_1RE1LF_1RA0RE_1LB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13427_02 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LG_1RE1LA_1LF0RD_---1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RG_1LE1RA_1RF0LD_---1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13427_03 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1RE_0RC0RA_1LF1RF_0RA0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13427_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE0LG_1LA1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13427_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE1LG_1LA0LG_0RF0LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13427_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0LG_1RC0LF_0LD0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13427_07 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RB_1RA0RF_0RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13427_08 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RF_1RA0RF_0RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13427_09 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RF_1RA0RF_1LG0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13427_10 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RF_1RA1RC_0RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13427_11 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RG_1RA0RF_0RC0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13427_12 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RB_1RA0RG_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13427_13 : ~halts (TM_from_str "1RB0LC_0RC0RE_0RD0LC_1LE1RG_0LF0RB_0LA---_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13427_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_0RD0LF_1LA0RG_1LB1RC_1RD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
