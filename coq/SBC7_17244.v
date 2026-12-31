(* SBC7_17244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17244_00 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RG0LD_1LA---_1RF1LG_1LC0RE_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LE_1LG0RD_1RA---_1LF1RG_1RC0LE_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17244_01 : ~halts (TM_from_str "1RB1RG_0LC0RF_---0LD_0LE1LF_1LA0RD_1RG1RA_1LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [0] [1] [0;0;1] [1] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17244_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_---0LD_0LE1LF_1RD1LA_1RG1RA_1LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [0] [1] [0;0;1] [1] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17244_03 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17244_04 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17244_05 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17244_06 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17244_07 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE0RD_0LC---_1LA0RG_1LE1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17244_08 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17244_09 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17244_10 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17244_11 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RA1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17244_12 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17244_13 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LA0LD_1LE0RE_0RB0LE_1RD---_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17244_14 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LA1LD_0LE---_1LB0RC_0RE0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1RA1RD_0RE---_1RB0LC_0LE0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
