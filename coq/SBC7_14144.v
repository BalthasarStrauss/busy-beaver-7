(* SBC7_14144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14144_00 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RG0LD_1LE0RC_1LA1LD_---1RG_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14144_01 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LA0RD_1RE0LC_1LA1RB_1LD---_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_0RA0LD_1LE0RC_1RA1LB_1RD---_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14144_02 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LG1LD_1LE0RB_0RA0RB_1LB---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14144_03 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LG1LD_1LE1LG_0RA0RB_1LB---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14144_04 : ~halts (TM_from_str "1RB0LF_0LC1RG_0RA1LD_1LE1LG_0RA0RB_1LB---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14144_05 : ~halts (TM_from_str "1RB0LF_0LC1RG_0RA1LD_1RE0RB_0LD1LA_1LB---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14144_06 : ~halts (TM_from_str "1RB0LF_0LC1RG_0RA1LD_1RE0RB_1LA1LA_1LB---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14144_07 : ~halts (TM_from_str "1RB0LF_0LC1RG_0RA1RD_1RE0RD_1LA0RB_1LA1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14144_08 : ~halts (TM_from_str "1RB0LF_0LC1RG_0RA1RD_1RE0RD_1LA0RB_1LA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14144_09 : ~halts (TM_from_str "1RB0LF_0LC1RG_0RA1RD_1RE0RG_1LA0RB_1LA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14144_10 : ~halts (TM_from_str "1RB0LF_0LC1RG_0RD1RC_1LE1RA_0LA0RC_0RB0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14144_11 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LD0RD_0RE1LD_1LF1RA_0LC1LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14144_12 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LD0RD_0RE1LD_1LF1RA_0RF1LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_14144_13 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LG1LD_1RE1LF_1RA0RD_---0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1RG1RD_1LE1RF_1LA0LD_---0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14144_14 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RA1LD_1LE0RB_0RA0RA_1LB---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
