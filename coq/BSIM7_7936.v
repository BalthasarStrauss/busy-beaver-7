(* BSIM7_7936.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7936) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78839037181018 ops=34346123 p=12 *)
Lemma bsim_7936_00 : halts (TM_from_str "1RB0RG_1RC1RG_1RD1LE_1LC---_0RG0LF_0LE1LF_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34346139). vm_cast_no_check (eq_refl (Some true)). Qed.
