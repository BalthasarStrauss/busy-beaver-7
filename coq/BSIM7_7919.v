(* BSIM7_7919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201363763586 ops=34097898 p=12 *)
Lemma bsim_7919_00 : halts (TM_from_str "1RB1RE_1LC0RD_1LF1LA_1LE0LD_1RA1LB_1RG---_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34097914). vm_cast_no_check (eq_refl (Some true)). Qed.
