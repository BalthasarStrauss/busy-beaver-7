(* SBC7_17001.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17001) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17001_00 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD0RC_0LA0RG_1LB---_1LD0LE_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17001_01 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD0RC_0LA0RG_1LB---_1LD0LE_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17001_02 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD1RA_0LA1LD_1LF---_0RD0RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17001_03 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD1RA_1RE0LB_1LF---_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17001_04 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD1RF_0LA1LD_0LD---_0RG1RB_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17001_05 : ~halts (TM_from_str "1RB1RE_0RC0LG_0LD1LA_0RE0LF_1LF---_0LA0RB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_0RD1RA_0LE0RF_1RF---_0RA0LB_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17001_06 : ~halts (TM_from_str "1RB1RE_0RC0LG_0LD1RA_0RE0LD_1LF---_0LA1RD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17001_07 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD---_1RE0LF_1LF0RG_0RB1LA_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17001_08 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD---_1RE0RC_1LF0RG_0RB1LA_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17001_09 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD---_1RE0RC_1LF1RB_0RB1LA_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17001_10 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD0RB_1LE1RA_0LF0LA_0LA1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17001_11 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17001_12 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17001_13 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17001_14 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD0RB_1LE1RA_0LF1LB_0LA1LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
