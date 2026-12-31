(* SBC7_17015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17015_00 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RG_1LC0RA_0LF0LE_0RD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [1] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17015_01 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RG_1LC0RC_0LG0LF_---1LD_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LG_1RC0LC_0RG0RF_---1RD_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17015_02 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RG_1LC0RF_0RD0LE_0LA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17015_03 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RG_1LC1RE_0RC0LF_0RD0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17015_04 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RG_1LC1RF_0RD0LE_0RC0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17015_05 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RG_1LC1RF_0RD0LE_0RC1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17015_06 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RG_1LC1RF_0RD0LE_0RC1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17015_07 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD0LB_0RE---_1RA0LF_1LE0LG_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17015_08 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD0LB_0RE---_1RA0LF_1LE0LG_1LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17015_09 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1LD_0RE---_1RA0LF_1LE0LG_1LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17015_10 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1RA_0LA0LF_0LD1RG_0RC1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17015_11 : ~halts (TM_from_str "1RB1RE_0RC0RD_1RD1LA_1LE1RF_1LC0LC_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1010 d1=1001 d1a=1001 *)
Lemma sbc7_17015_12 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LD---_1LD1LA_0RF0LE_1LC1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [1;0] [0] [1;0;1;0] [1;0;0;1] [1;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17015_13 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LD0LG_1LA0LB_1RB1LF_0LA1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_0RD0RG_1RA0RB_1LB1RF_0RA1RC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17015_14 : ~halts (TM_from_str "1RB1RE_0RC0RE_0RD---_1RE0RC_1LE0LF_0LG1RA_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
