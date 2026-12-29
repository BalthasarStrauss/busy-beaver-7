(* SBC7_8047.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8047) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8047_00 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LE0RB_0RG1RF_1LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8047_01 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LE1LE_0RG1RF_1LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8047_02 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LE1RE_0RG1RF_1LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_8047_03 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RF_1LE0LG_0LA0RA_0RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD1LF_1RE0RG_0RA0LA_0LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_8047_04 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RF_1LE0LG_0LA1LE_0RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD1LF_1RE0RG_0RA1RE_0LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_8047_05 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RF_1LE1LG_0LA0RA_0RA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD1LF_1RE1RG_0RA0LA_0LA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8047_06 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8047_07 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RG_1LE---_1RG1LA_1LE0LB_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD1LG_1RE---_1LG1RA_1RE0RB_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_8047_08 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1RE_0LA0LB_1RF---_0RG0RB_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_8047_09 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1RE_0LA0LB_1RF---_0RG0RB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8047_10 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1RE_0LA0LG_0RF---_1RC0RB_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8047_11 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1RE_0LA1LD_0RF0RG_1RA0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8047_12 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1RE_0LA1LD_0RF0RG_1RA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8047_13 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1RE_0LA1LD_0RF0RG_1RA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8047_14 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1RE_0LA1LD_0RF0RG_1RA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
