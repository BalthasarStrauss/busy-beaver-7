(* SBC7_13804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13804_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_0RF1LE_0RA1RF_0LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13804_01 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_0RF1LE_0RA1RF_0LC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13804_02 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_1LA1LE_1LF0RB_0RA0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13804_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RD_0RF1LE_0RF0LD_0LA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13804_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RE_1LC0LE_1LF0RA_1LA1RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13804_05 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RE_1LF0LE_1LF0RA_1LA1RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_13804_06 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RG_0LF1LE_0RA0RF_0RC0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13804_07 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LE_1RE0LD_0RF0RE_0LC1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13804_08 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RC_1LF0RE_1RF---_0LA1RG_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13804_09 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RE_1LE1RD_0RB0RF_0LE0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13804_10 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RE_1LE1RD_0RB0RF_1RC0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13804_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RE_1LE1RE_0RF0RF_0RB0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13804_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD---_1LA1RE_1LA0RF_1RG0RD_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_13804_13 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0LE_1RG1LC_1LF0RG_0RE---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0RE_1LG1RC_1RF0LG_0LE---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_13804_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0LE_1RG1LC_1LF0RG_1RE---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0RE_1LG1RC_1RF0LG_1LE---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
