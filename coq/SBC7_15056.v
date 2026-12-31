(* SBC7_15056.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15056) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15056_00 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RD0LC_0LB1LE_1RB0RG_1LA1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15056_01 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_0LA1RE_1LB---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15056_02 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_0LB1RE_1LB---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15056_03 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_0RE1RE_1LB---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15056_04 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_1LC1RE_1LB---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15056_05 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_1RB1RE_1LB---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15056_06 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_1RF0RE_1LD---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15056_07 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_1RF1RE_1LB---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15056_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LF_0RB---_1RD0LA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE0RF_0LB---_1LD0RA_1LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15056_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LG_0RF0RC_0LG---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15056_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LG_0RF0RC_1RB---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15056_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LG_0RF1RE_1RB---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=1 *)
Lemma sbc7_15056_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE1LC_0RE1LF_0RB---_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15056_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LG1RD_0RB1LE_0RG0RA_0RB---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=001100 d1a=- *)
Lemma sbc7_15056_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RA0LD_0LE0LA_0LB---_1RF0RC_1LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;1;1;1;0;0] [0;0;1;1;0;0] [0;1;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.
