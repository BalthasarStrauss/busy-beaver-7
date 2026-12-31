(* SBC7_18734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18734_00 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RA_1RE1RE_1LA1RB_0LG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_18734_01 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RC_0RE---_1LC1RF_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18734_02 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0RA_0RG1RE_1LA---_0LD0LC_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18734_03 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0RA_0RG1RE_1LA---_0LD0LF_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18734_04 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0RA_0RG1RE_1LF---_0LD0LF_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18734_05 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0RF_1RC1RE_1LA---_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18734_06 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB0RG_0RB1LE_0LA---_1LB1RE_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18734_07 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1LF_---1RE_0LC0RA_1LG0RE_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LD_1RB1RF_---1LE_0RC0LA_1RG0LE_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18734_08 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1RA_0LB1RE_1LA0LC_0LG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18734_09 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1RA_0LB1RE_1LA0LC_0LG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18734_10 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1RA_0LB1RE_1LA1RB_0LG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18734_11 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1RA_0LG1RE_1LA1RB_0LG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18734_12 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1RA_1LG1RE_1LA1RB_0LG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18734_13 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1RA_1RE1RE_1LA0LC_0LG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18734_14 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1RA_1RE1RE_1LA0LC_0LG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
