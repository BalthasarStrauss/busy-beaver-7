(* SBC7_15376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15376_00 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1RF_1RE1RD_1RA1RC_1RD0LG_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15376_01 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1RF_1RE1RD_1RA1RC_1RD0LG_1LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15376_02 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1RF_1RE1RD_1RA1RC_1RD0LG_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_15376_03 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1LE0RC_1LF0RG_1RG0LA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RB_1RE0LC_1RF0LG_1LG0RA_1LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A B [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15376_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RA_0RB1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15376_05 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RA_1RB1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15376_06 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RG_0RB1RF_0RD0RE_0LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15376_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RG_1RB1RF_0RD0RE_0LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15376_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RG_1RG1RF_0RD0RE_0LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=1 *)
Lemma sbc7_15376_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LD_1RE1LG_1RC0RF_1RA0RE_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15376_10 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LD_1RE1RG_0RC1RF_0RA0RE_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15376_11 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_1RD1RE_0RA0RF_0RC0LA_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15376_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_1RD1RE_0RA0RF_0RC0LA_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15376_13 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_1RE0RG_1RB1RF_0RD0RE_0LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15376_14 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE0LG_1RF1LB_0RC1RD_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE0RG_1LF1RB_0LC1LD_0LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.
