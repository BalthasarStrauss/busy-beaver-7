(* SBC7_16349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16349_00 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RD_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16349_01 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RD_1RE---_1LA0RG_0RG1RE_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16349_02 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LA_0RE0LG_1LB1RB_1RD0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA1RA_0LE0RG_1RB1LB_1LD0RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16349_03 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LA_1RE---_1LA0RG_0RG1RE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16349_04 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LA_1RE---_1LA0RG_0RG1RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16349_05 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LA_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16349_06 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LA_1RE---_1LA0RG_0RG1RE_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16349_07 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LA_1RE---_1LA0RG_1RG1RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_16349_08 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LA_1RE1LG_1RC1RD_0LD0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA1RA_1LE1RG_1LC1LD_0RD0RC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [1;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16349_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LC_1LC0RE_0RB1LA_1LG---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA1RC_1RC0LE_0LB1RA_1RG---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16349_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1RD_1RE---_1LA0RG_0RG1RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16349_11 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1RD_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16349_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1RD_1RE---_1LA0RG_0RG1RE_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16349_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE0RD_1LB0RG_0LF---_1RG1RB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_16349_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1LA_0RE---_1RA0LG_1RE0RC_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1RA_0LE---_1LA0RG_1LE0LC_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
