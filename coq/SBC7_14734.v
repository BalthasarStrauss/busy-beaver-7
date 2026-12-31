(* SBC7_14734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14734_00 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RE_0LE---_1RG1LF_1RB0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14734_01 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RE_0LE0RC_0RG0RF_1LA---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14734_02 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RE_0LE0RG_1RG1RF_1LD---_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14734_03 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RF_0LE---_1RB1LB_1LC1RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14734_04 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RF_0LE---_1RB1LB_1RG0LC_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14734_05 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RF_0LE---_1RB1LB_1RG0LE_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14734_06 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RF_0LE---_1RB1LB_1RG1RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14734_07 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RF_0LE1RG_0LF1LA_1RG0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14734_08 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14734_09 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LA1RD_0RE0LF_1LC0LG_1LE0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RC_1RA1LD_0LE0RF_1RC0RG_1RE0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14734_10 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RA_0LE1RG_1LF0RD_0LA0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14734_11 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RA_0LE1RG_1LF1RF_0LA0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14734_12 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RE_0LE0RB_1RG0RF_0LC---_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14734_13 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RF_0LE---_1LG0RF_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14734_14 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RF_0LE---_1LG0RF_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
