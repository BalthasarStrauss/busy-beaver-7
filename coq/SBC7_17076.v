(* SBC7_17076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17076_00 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC1LF_1RB---_1LG0RA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17076_01 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RF0LD_0RE0LG_0LB---_0LF1RA_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17076_02 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RF0LD_0RE0LG_0LB---_1RB1RA_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17076_03 : ~halts (TM_from_str "1RB1RE_1LC0RD_---1LA_1LG1RA_0RG0LF_0RA0LA_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17076_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_0LE1RB_0LC---_1RG0RF_0LB0RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17076_05 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RF1RB_1RE---_1LF0LG_0RB0LG_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17076_06 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RF1RB_1RE---_1LF0RF_0RB0LG_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17076_07 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LC_0RG1RE_0LF0RF_1RA0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17076_08 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LC_0RG1RE_1LF0RF_1RA0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17076_09 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LC_1RG1RE_0LF0RF_1RA0LB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17076_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LC_1RG1RE_1LF0RF_1RA0LB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17076_11 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LD1LB_1RE1LG_---0RF_1LB0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RD1RB_1LE1RG_---0LF_1RB0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17076_12 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LD1LB_1RE1LG_---0RF_1LB0RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RD1RB_1LE1RG_---0LF_1RB0LA_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17076_13 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RA1LA_1RE0LE_1LF1RG_---0LG_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17076_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RA1RB_1RE---_1LF0RG_0LA0LF_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
