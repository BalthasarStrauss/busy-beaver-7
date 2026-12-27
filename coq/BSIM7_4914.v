(* BSIM7_4914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29704225190165 ops=25964965 p=12 *)
Lemma bsim_4914_00 : halts (TM_from_str "1RB0LC_0LA1RE_1LD0RA_1LA1LG_0RF0RE_1LF1LA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25964981). vm_cast_no_check (eq_refl (Some true)). Qed.
