(* SBC7_15800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15800_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_0LE0LC_0LC0RA_1RG0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_0RE0RC_0RC0LA_1LG0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15800_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0LA_0LB0LE_1LG0LF_1LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD0RA_0RB0RE_1RG0RF_1RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15800_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0LA_0LB0LE_1LG0LF_1LG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD0RA_0RB0RE_1RG0RF_1RG---_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15800_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0LA_0LB0LE_1LG0LF_1LG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD0RA_0RB0RE_1RG0RF_1RG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15800_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0LA_0LB0LE_1LG1LF_0RD---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD0RA_0RB0RE_1RG1RF_0LD---_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15800_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RF_0RE1RE_1LA0LE_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15800_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0LA_0LE1RF_0LA0RC_1LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [1] [0;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15800_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RD_0LE1RF_0LA0RC_1LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [1] [0;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15800_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RD_0LE0RA_1LA1RF_0RG---_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15800_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RF_1LC0LE_1LA---_1LA0RG_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15800_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RF_1LC0LE_1LA---_1LG0RG_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15800_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE1LF_1LA1RF_0RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15800_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE1LF_1LA1RF_0RG---_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15800_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE1RF_1LA1RC_---1LG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15800_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1RE1LC_---0LD_0LG0RC_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RF_1LE1RC_---0RD_0RG0LC_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
