(* SBC7_9556.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9556) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_9556_00 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RF_1LE1RA_0LF1LG_0LA0LA_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9556_01 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LE_0RF0LA_0LC1RG_1RA0RB_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9556_02 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LG_1RF0LA_0LF0LB_1RC0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0RG_1LF0RA_0RF0RB_1LC0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9556_03 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LG_1RF0LA_0LF1LB_1RC0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0RG_1LF0RA_0RF1RB_1LC0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9556_04 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_0RF0LA_0LC0RG_1RA0RB_0LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9556_05 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_0RF0LA_0LC1RG_1RA0RB_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9556_06 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_0RF0LA_0LC1RG_1RA0RB_0LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9556_07 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RF0LA_0LC0RF_1RG0LC_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9556_08 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RF0LA_0RE0LC_1RG0RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9556_09 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_1RE0LF_1LD0LE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9556_10 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_1RE0LF_1LD0LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9556_11 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_1RF0LC_1LD0LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9556_12 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_1RF0LF_1LD0LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_9556_13 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_0LG0LA_1RF0LC_0RC0RB_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_9556_14 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_0LE0LA_0LA0LC_1RG1RD_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.
