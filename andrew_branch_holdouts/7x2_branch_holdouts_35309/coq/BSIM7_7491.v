(* BSIM7_7491.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1111601259044 ops=358930678 p=4 *)
Lemma bsim_7491_00 : halts (TM_from_str "1RB0LC_0RC0RC_0RD1LA_1LE1RA_0LF---_1LG1LD_1LC0LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 358930694). vm_cast_no_check (eq_refl (Some true)). Qed.
