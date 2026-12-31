(* SBC7_19182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19182_00 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19182_01 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RD1RD_1LE0LB_1RB0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19182_02 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RD1RD_1LE0LB_1RB0LD_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19182_03 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RD1RD_1LE0LD_1RB1LC_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19182_04 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RD1RD_1LE0LD_1RB1LC_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19182_05 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RD1RD_1LE0LD_1RB1LC_1RA1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19182_06 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19182_07 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD0RC_0LE1RE_1LA1LC_1RD1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19182_08 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1LC_0LE0LB_1RD1LE_0RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1RD1RC_0RE0RB_1LD1RE_0LG1LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19182_09 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1RC_1RE0LC_1LC0RA_0RE1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19182_10 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1RC_1RF0LE_0RD1LB_0LE1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19182_11 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1RC_1RF0LE_0RD1LB_0LE1RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19182_12 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1RD_1LC1LE_1LC0LE_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19182_13 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1RD_1LC1LE_1LC0LE_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19182_14 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1RD_1LE0LB_1RB0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
