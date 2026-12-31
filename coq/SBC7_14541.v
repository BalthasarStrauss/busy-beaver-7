(* SBC7_14541.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14541) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14541_00 : ~halts (TM_from_str "1RB0RB_0LC1RB_0LF1RD_0RE1LD_1RF1RA_1RG1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_14541_01 : ~halts (TM_from_str "1RB0RB_0LC1RB_0LF1RD_0RE1LD_1RF1RA_1RG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_14541_02 : ~halts (TM_from_str "1RB0RB_0LC1RB_0LF1RD_0RE1LD_1RF1RA_1RG1LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14541_03 : ~halts (TM_from_str "1RB0RB_0LC1RC_0RG0LD_1LE0RE_1RF1LB_---0RB_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LC_0LG0RD_1RE0LE_1LF1RB_---0LB_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14541_04 : ~halts (TM_from_str "1RB0RB_0LC1RD_0LF1LD_0LE0RE_1LB1RG_0RG---_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14541_05 : ~halts (TM_from_str "1RB0RB_0LC1RD_0LF1RD_0RE1LD_1RF1RA_1RG1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14541_06 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB0RF_0LG---_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14541_07 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB0RF_1LG---_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14541_08 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14541_09 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14541_10 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14541_11 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14541_12 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14541_13 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14541_14 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
