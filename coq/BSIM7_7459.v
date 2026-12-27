(* BSIM7_7459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85548209715711 ops=22503845 p=12 *)
Lemma bsim_7459_00 : halts (TM_from_str "1RB1RE_1LC0RB_1LD0RC_1RE0LD_1RF0LD_0RG---_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22503861). vm_cast_no_check (eq_refl (Some true)). Qed.
