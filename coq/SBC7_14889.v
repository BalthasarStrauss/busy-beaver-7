(* SBC7_14889.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14889) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14889_00 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA1RE_0LF0LA_1LD0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14889_01 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA1RF_0LF---_1LD0LA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14889_02 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_1RE1RF_0LC1LF_---0LA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14889_03 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_1RE1RF_0LC1LF_---0LA_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14889_04 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RD_1LE0LA_1RB1LF_1LA1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD1LD_1RE0RA_1LB1RF_1RA1RB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14889_05 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RE_0LE---_1RF0LB_0RC0RD_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14889_06 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RF_0LA0RB_0LC---_0RD0RE_1RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14889_07 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RF_0LA1RE_0LC0LA_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14889_08 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RF_0LA1RF_0LC---_0RG0LA_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14889_09 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD---_1LE0RG_1RA1RF_0RD0LG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14889_10 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD0LG_0LE0LC_0RA1LF_0RD1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14889_11 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1LG_0LE---_1RB1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1RG_0RE---_1LB1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14889_12 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1LG_1LA0RA_---1LF_1LG0LC_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1RG_1RA0LA_---1RF_1RG0RC_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_14889_13 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RA_0LA0LD_0RF---_1RG1LG_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14889_14 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RA_0LA1LF_0LC0RG_0RE1LA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
