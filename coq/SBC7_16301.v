(* SBC7_16301.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16301) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16301_00 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LE0LG_0LG0LA_0LB---_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16301_01 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LE0RB_1LG0LA_0LB---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16301_02 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RG_0LA1RE_1LB1RF_0RB0RC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=110 d1=100 d1a=- *)
Lemma sbc7_16301_03 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RF_1LA0RB_1LD0RC_---1RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [1] [1;1] [1] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16301_04 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RG_0LA1RE_1LB1RF_0RB0RC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16301_05 : ~halts (TM_from_str "1RB1LE_1RC0LE_0RD1LB_1LE1RF_1RD0LA_0RE1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16301_06 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RA_1RE0LD_0LA0LF_0RG0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD0LA_1LE0RD_0RA0RF_0LG0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16301_07 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RG_1LA1RD_0LC0LF_1LB1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD0LG_1RA1LD_0RC0RF_1RB1RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_16301_08 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1RF_---1RA_1LD0LF_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_16301_09 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0LA_1RE1RB_1LA0LF_1LG0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0RA_1LE1LB_1RA0RF_1RG0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_16301_10 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0LA_1RE1RB_1LA0LF_1LG0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0RA_1LE1LB_1RA0RF_1RG0LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16301_11 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RA_0RE1RA_1LF0LA_1RG0RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LA_0LE1LA_1RF0RA_1LG0LF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16301_12 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RA_0RE1RG_1LF0LA_1RA0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LA_0LE1LG_1RF0RA_1LA0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16301_13 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1LB_1LE1RE_0RF0LA_1RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16301_14 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1LB_1LE1RF_---0LA_0RG0LA_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
