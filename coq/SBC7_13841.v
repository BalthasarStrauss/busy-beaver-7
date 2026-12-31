(* SBC7_13841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_00 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1LC_1LC1RG_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_01 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1LC_1LC1RG_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_02 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1LG_1LC1RA_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_03 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1LG_1LD1RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13841_04 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RC_1RE1LF_0RF0LG_1LG1LB_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD0LC_1LE1RF_0LF0RG_1RG1RB_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_13841_05 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_0RE0LG_1RF1LD_1LD1RA_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_06 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF0LE_1LC1RG_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_07 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF0LE_1LC1RG_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_08 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF0LE_1LC1RG_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_09 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF0LG_1LC1RA_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_10 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF0LG_1LC1RA_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_11 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF0RG_1LC1RA_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_12 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF1LC_1LC1RG_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_13 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF1LC_1LC1RG_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13841_14 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF1LC_1LC1RG_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
