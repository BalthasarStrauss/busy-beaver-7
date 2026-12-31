(* SBC7_17016.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17016) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17016_00 : ~halts (TM_from_str "1RB1RE_0RC0RE_0RD---_1RE0RC_1LE0LF_0LG1RA_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17016_01 : ~halts (TM_from_str "1RB1RE_0RC0RE_0RD---_1RE0RC_1LE0LF_0LG1RA_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17016_02 : ~halts (TM_from_str "1RB1RE_0RC0RE_0RD0RB_1LE1RA_0LF---_0LA1LG_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17016_03 : ~halts (TM_from_str "1RB1RE_0RC0RE_0RD0RB_1LE1RA_0LF0LG_0LA1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17016_04 : ~halts (TM_from_str "1RB1RE_0RC0RE_0RD0RB_1LE1RA_0LF0RG_0LA1LE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_17016_05 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0LB_1LA0LE_1RF0LC_1RG---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_17016_06 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0LB_1LA0LE_1RF0LC_1RG---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17016_07 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0LC_0RB0RD_1LF1RA_0LG1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17016_08 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0LG_0LA0LD_0LF1LB_1LA1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD0RG_0RA0RD_0RF1RB_1RA1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17016_09 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0LG_0LA0LD_0LF1RB_1LB1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD0RG_0RA0RD_0RF1LB_1RB1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17016_10 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0LG_0LA0LE_0LF0RE_1LB1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD0RG_0RA0RE_0RF0LE_1RB1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17016_11 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0RA_0RE0LC_1RG1LF_0LD---_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17016_12 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0RD_0LA1LB_0LF---_0LD1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD0LD_0RA1RB_0RF---_0RD1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17016_13 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0RD_0LA1LB_0LF---_0LD1LG_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD0LD_0RA1RB_0RF---_0RD1RG_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17016_14 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1LG_0LA0LE_0LF1RB_1LB1LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1RG_0RA0RE_0RF1LB_1RB1RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.
