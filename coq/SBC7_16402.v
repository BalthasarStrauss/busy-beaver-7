(* SBC7_16402.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16402) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16402_00 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_0RE0LF_0LF---_0LA0LB_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16402_01 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_0RE0LF_0LF---_0LA0LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16402_02 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_0RE0RE_0LF---_0LA0LB_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16402_03 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_0RE0RE_0LF---_0LA0LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16402_04 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_1RE0LA_0LA---_0LA0LB_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16402_05 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_1RE0LA_0LA---_0LA0LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16402_06 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_1RE0LA_0LD---_0LA0LB_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16402_07 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_1RE0LA_0LD---_0LA0LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16402_08 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_1RE0LA_1LF---_0LA1RD_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16402_09 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RG_0LE0LB_1LB0RF_0LD---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1LD1LG_0RE0RB_1RB0LF_0RD---_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16402_10 : ~halts (TM_from_str "1RB1LF_0RC1RA_0LD0RA_1LE0LD_1LF1LC_0LG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_0RD0LA_1RE0RD_1RF1RC_0RG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16402_11 : ~halts (TM_from_str "1RB1LF_0RC1RA_0LD0RA_1LE0LD_1LF1LC_0LG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_0RD0LA_1RE0RD_1RF1RC_0RG0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_16402_12 : ~halts (TM_from_str "1RB1LF_0RC1RA_0RD0RB_1RE0LC_1LB0LA_1LG0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;1;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16402_13 : ~halts (TM_from_str "1RB1LF_0RC1RA_0RD0RB_1RE0RG_0LA1LD_1LE0LC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16402_14 : ~halts (TM_from_str "1RB1LF_0RC1RA_0RD0RB_1RE1LF_0LA0LG_1LE0LC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.
