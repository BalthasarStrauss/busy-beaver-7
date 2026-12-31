(* SBC7_16401.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16401) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=1 *)
Lemma sbc7_16401_00 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RD_1RE0RA_1LE0LA_0LD0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_0RD1LD_1LE0LA_1RE0RA_0RD0RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=1 *)
Lemma sbc7_16401_01 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RD_1RE0RA_1LE0LA_0LD0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_0RD1LD_1LE0LA_1RE0RA_0RD0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16401_02 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RF_1RE0LD_1LA---_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16401_03 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD0RB_0LE0RA_1LD0LF_0LG---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16401_04 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0LE_0RE0RE_0LA1RE_1LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0RE_0LE0LE_0RA1LE_1RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16401_05 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0LE_0RE0RG_0LA1RE_1LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0RE_0LE0LG_0RA1LE_1RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16401_06 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0LE_0RE1RB_0LA1RE_1LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0RE_0LE1LB_0RA1LE_1RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16401_07 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0LG_0RE1RB_0LA1RE_1LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0RG_0LE1LB_0RA1LE_1RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16401_08 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0RE_0RD1LE_0LA1RB_1LD0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0LE_0LD1RE_0RA1LB_1RD0RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16401_09 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0RE_0RD1LE_0LA1RB_1LD0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0LE_0LD1RE_0RA1LB_1RD0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_16401_10 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD0RE_1RE1RA_0LA0LB_1RC0LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16401_11 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_0RE0LA_0LF---_0LA0LB_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16401_12 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_0RE0LA_0LF---_0LA0LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16401_13 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_0RE0LA_1LC---_0LA0LB_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16401_14 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RA_0RE0LA_1LC---_0LA0LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
