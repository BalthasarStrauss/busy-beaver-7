(* SBC7_16929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16929_00 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RG0LD_1LA---_1RF1LG_1LC0RE_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_1LG0RD_1RA---_1LF1RG_1RC0LE_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16929_01 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LA1RD_0RE0LD_1LC1RA_0LF0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16929_02 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LF1LD_1LE0RA_1RD0LC_0RD0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16929_03 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LF1LD_1LE0RA_1RD0LC_0RD1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16929_04 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16929_05 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16929_06 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RD1RD_1LA0RG_0RF0LE_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16929_07 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RD1RD_1LA0RG_0RF0LE_1LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16929_08 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16929_09 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RG1LD_0RA---_1LF0RC_1RG0LB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16929_10 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RG1RD_0LA---_0RF0LE_1LG1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16929_11 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RG1RD_1LA---_0RF0LE_1LB1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16929_12 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RG1RD_1LA---_0RF0LE_1LD1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16929_13 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RG1RD_1LA0LB_---1LF_1RG0LD_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16929_14 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
