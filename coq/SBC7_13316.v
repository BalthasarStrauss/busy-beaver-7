(* SBC7_13316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13316_00 : ~halts (TM_from_str "1RB0LB_1LC0LG_---0LD_0RE1LE_0LF0RA_1RA1LC_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13316_01 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LD1LC_1RD1RE_0RA0RF_1RE0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13316_02 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LD0RD_0LF0RE_0RC1LA_1RE1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RG_1RD0LD_0RF0LE_0LC1RA_1LE1RF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13316_03 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LE0LD_0LE---_1RF0LB_1LA0RF_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RG_1RE0RD_0RE---_1LF0RB_1RA0LF_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_13316_04 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LF0LD_1RE0LB_0RF1LC_0RB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RG_1RF0RD_1LE0RB_0LF1RC_0LB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C B [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13316_05 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RF1LD_1LE0RG_0LC1RA_0RD---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RG_1LF1RD_1RE0LG_0RC1LA_0LD---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13316_06 : ~halts (TM_from_str "1RB0LB_1LC0RA_1RF0LD_1LE0RC_0LC1LG_0RD0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LA_1LF0RD_1RE0LC_0RC1RG_0LD0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13316_07 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE1RF_0LD1RE_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=010111 d1a=- *)
Lemma sbc7_13316_08 : ~halts (TM_from_str "1RB0LB_1LC0RC_0RE1LD_0LE0LG_1RE1RF_0RA0RB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13316_09 : ~halts (TM_from_str "1RB0LB_1LC0RC_1LD0RD_1LF0RE_1LF0LG_1RB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_1RD0LD_1RF0LE_1RF0RG_1LB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13316_10 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF1RD_0LG1LE_---0LC_1RB0RD_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13316_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_---0LD_0RE1LE_0LF0RA_1LG0RF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13316_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_---0LD_1RE1LF_1RB0LG_0LG1LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13316_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_---0LD_1RE1LF_1RB0RA_0LG0LB_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13316_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_---0LD_1RE1LF_1RB0RA_0LG1LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
