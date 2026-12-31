(* SBC7_16551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16551_00 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1LE0LD_1RF1RG_0LB0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16551_01 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1RE0LD_0LF0RA_1LD0RE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16551_02 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC1RF_0LF1RA_0RA1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16551_03 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC1RF_1LD1RA_0RA0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16551_04 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC1RF_1RF1RA_1LD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16551_05 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1RD_---1RE_1LF0RA_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16551_06 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RF0LD_1LE1LG_0LC0LB_0RA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LF0RD_1RE1RG_0RC0RB_0LA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16551_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_---0LD_1RE1LF_0RF0LB_0LA1LD_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_---0RD_1LE1RF_0LF0RB_0RA1RD_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16551_08 : ~halts (TM_from_str "1RB1LG_1LC0RD_---1RD_1RE0LC_1LF0RA_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16551_09 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LF0RD_0RA1LE_0LC1LA_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0RF0LD_0LA1RE_0RC1RA_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16551_10 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA1LD_0LE1LF_1RF0LG_0RB---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0LA1RD_0RE1RF_1LF0RG_0LB---_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16551_11 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA1LD_1RE---_1LA0RF_0RB0LE_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16551_12 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RE1LD_0LE0RA_0RB1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0LE1RD_0RE0LA_0LB1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16551_13 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RF1LD_1RE---_1LA0RF_0RB0LE_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_16551_14 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_1LD1LE_1RF---_1LC0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_1RD1RE_1LF---_1RC0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G C [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
